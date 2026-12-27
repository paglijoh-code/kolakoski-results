import GapEnds
import SupInst

/-! signed-gaps, conclusion 2: of two cuts with one history and different neighbours, at least one
eventually has a supplied neighbour along its orbit. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
variable {a b c d x y z r q n m N M B t i j u v a' b' c' d' : ℕ} {S : ℕ → ℕ → Prop}

lemma after_letter (x : ℕ) : k (P x+1) = if k x then x.bodd else !x.bodd := by
  cases h : k x with
  | true => simpa using k_P_succ h
  | false =>
    have := P_succ x
    rw [h] at this
    simp only [val,Bool.false_eq_true,ite_false] at this
    rw [← this,k_P]
    simp

lemma before_letter (hx : 2 ≤ x) : k (P x-2) = if k (x-1) then !x.bodd else x.bodd := by
  have p := prev_double x hx
  have q := k_P_pred (x := x) (by omega)
  have e : (x-1).bodd = !x.bodd := by
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ x by omega)
    simp [Nat.bodd_add]
  rw [e] at q
  rw [q] at p
  cases h : k (x-1) <;> rw [h] at p <;> cases h' : k (P x-2) <;> cases h'' : x.bodd <;>
    simp_all

lemma ceq_right (h : ceq x y) : ceq (right x) (right y) := by
  refine all_bits.mpr fun m => ?_
  have p := all_bits.mp (ceq_P h) m
  have e : k (P x) = k (P y) := by rw [k_P,k_P]; exact h 0
  exact (Dek.phs_step_iff e).mpr p

lemma ceq_left (hx : 1 ≤ x) (hy : 1 ≤ y) (h : ceq x y) : ceq (left x) (left y) := by
  refine all_bits.mpr fun m => ?_
  have p := all_bits.mp (ceq_P h) m
  have b := h 0
  simp only [Function.iterate_zero_apply] at b
  have f {z : ℕ} (hz : 1 ≤ z) : (z-1).bodd = !z.bodd := by
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hz
    simp [Nat.bodd_add]
  have e : k (P x-1) = k (P y-1) := by
    rw [k_P_pred hx,k_P_pred hy,f hx,f hy,b]
  have px := le_P x
  have py := le_P y
  apply (Dek.phs_step_iff e).mp
  rwa [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)]

lemma right_pair (h : ceq x y) (ne : k x ≠ k y) (t : ℕ) :
    ceq (right^[t] x) (right^[t] y) ∧ k (right^[t] x) ≠ k (right^[t] y) := by
  induction t with
  | zero => exact ⟨h,ne⟩
  | succ t ih =>
    simp only [Function.iterate_succ_apply']
    refine ⟨ceq_right ih.1,?_⟩
    have b := ih.1 0
    have n := ih.2
    simp only [Function.iterate_zero_apply] at b
    show k (P _+1) ≠ k (P _+1)
    rw [after_letter,after_letter,b]
    revert n
    cases k (right^[t] x) <;> cases k (right^[t] y) <;> cases (right^[t] y).bodd <;> decide

lemma left_pair (hx : 3 ≤ x) (hy : 3 ≤ y) (h : ceq x y) (ne : k (x-1) ≠ k (y-1)) (t : ℕ) :
    ceq (left^[t] x) (left^[t] y) ∧ k (left^[t] x-1) ≠ k (left^[t] y-1) := by
  induction t with
  | zero => exact ⟨h,ne⟩
  | succ t ih =>
    have gx := left_iter_ge hx t
    have gy := left_iter_ge hy t
    simp only [Function.iterate_succ_apply']
    refine ⟨ceq_left (by omega) (by omega) ih.1,?_⟩
    have b := ih.1 0
    have n := ih.2
    simp only [Function.iterate_zero_apply] at b
    show k (P _-1-1) ≠ k (P _-1-1)
    rw [Nat.sub_sub,Nat.sub_sub,before_letter (by omega),before_letter (by omega),b]
    revert n
    cases k (left^[t] x-1) <;> cases k (left^[t] y-1) <;> cases (left^[t] y).bodd <;> decide

lemma first_two (h : Shape b a') (e : k b = true) : b%2 = 0 := by
  obtain ⟨_,_,g⟩ := kinds h
  have s := (sums b).1
  rw [e] at s
  simp only [val,ite_true] at s
  unfold IsD IsX IsY at g
  omega

lemma last_two (h : Shape b a') (e : k (a'-1) = true) : b%2 = 1 := by
  obtain ⟨p,_,g⟩ := kinds h
  have s := (sums b).2.2.2
  rw [show b+3 = a'-1 by omega,e] at s
  simp only [val,ite_true] at s
  rw [show a'-1 = b+3 by omega] at s
  unfold IsD IsX IsY at g
  omega

section
variable (A : ¬ Supply 3 3) (H : Sup S) (G : Good S M)
include A H G

theorem flank_right (hb : 3 ≤ b) (hc : 3 ≤ c) (h : ceq b c) (ne : k b ≠ k c) :
    ∃ d, (d = b ∨ d = c) ∧ ∃ I, ∀ i ≥ I, S (right^[i] d) (right^[i] d+1) := by
  by_contra! no
  obtain ⟨N,hN⟩ := G.between
  have all {d : ℕ} (hd : d = b ∨ d = c) (i : ℕ) (hi : 1 ≤ i) :
      ¬ S (right^[i] d) (right^[i] d+1) := by
    intro s
    obtain ⟨j,ij,g⟩ := no d hd i
    apply g
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le ij
    clear ij g
    induction e with
    | zero => exact s
    | succ e ih =>
      rw [← Nat.add_assoc,Function.iterate_succ_apply']
      have := right_far' d (i+e)
      exact after_pad H (by omega) ih
  have edge {d : ℕ} (hd : d = b ∨ d = c) : ∃ a a' b', M ≤ a ∧
      Nx S a (right^[N+1] d) a' b' ∧ ∀ t, right^[t] (right^[N+1] d) < left^[t] a' := by
    obtain ⟨p,q,p',q',g,l,lo,hi⟩ := hN (right^[N+1] d) (by have := right_far' d (N+1); omega)
    obtain ⟨e,w⟩ := right_edge H G A (fun s => by
      rw [← Function.iterate_add_apply]; exact all hd _ (by omega)) g l lo hi
    rw [e]
    exact ⟨p,p',q',l,g,w⟩
  obtain ⟨p,p',q',l,g,w⟩ := edge (Or.inl rfl)
  obtain ⟨u,u',v',m,f,z⟩ := edge (Or.inr rfl)
  refine no_constant H G A g l w 0 fun t => ?_
  have pr := right_pair h ne (t+(N+1))
  rw [Function.iterate_add_apply right t (N+1) b,Function.iterate_add_apply right t (N+1) c] at pr
  have g₁ := G.iter g l t
  have f₁ := G.iter f m t
  have s₁ := (G.shape g₁.2 g₁.1).resolve_left (not_le.mpr (w t))
  have s₂ := (G.shape f₁.2 f₁.1).resolve_left (not_le.mpr (z t))
  have par := pr.1 0
  simp only [Function.iterate_zero_apply] at par
  cases e : k (right^[t] (right^[N+1] b)) with
  | true => exact first_two s₁ e
  | false =>
    have := first_two s₂ (by
      cases e' : k (right^[t] (right^[N+1] c)) with
      | true => rfl
      | false => exact (pr.2 (e.trans e'.symm)).elim)
    rwa [Nat.mod_two_of_bodd,par,← Nat.mod_two_of_bodd]

theorem flank_left (hb : 3 ≤ b) (hc : 3 ≤ c) (h : ceq b c) (ne : k (b-1) ≠ k (c-1)) :
    ∃ d, (d = b ∨ d = c) ∧ ∃ I, ∀ i ≥ I, S (left^[i] d-1) (left^[i] d) := by
  by_contra! no
  obtain ⟨N,hN⟩ := G.between
  have all {d : ℕ} (hd : d = b ∨ d = c) (i : ℕ) (hi : 2 ≤ i) :
      ¬ S (left^[i] d-1) (left^[i] d) := by
    intro s
    obtain ⟨j,ij,g⟩ := no d hd i
    apply g
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le ij
    clear ij g
    induction e with
    | zero => exact s
    | succ e ih =>
      rw [← Nat.add_assoc,Function.iterate_succ_apply']
      have := left_iter_ge (show 3 ≤ d by omega) (i+e)
      exact before_pad H (by omega) ih
  have edge {d : ℕ} (hd : d = b ∨ d = c) : ∃ a b₁ b', M ≤ a ∧
      Nx S a b₁ (left^[N+2] d) b' ∧ ∀ t, right^[t] b₁ < left^[t] (left^[N+2] d) := by
    have big := left_iter_ge (show 3 ≤ d by omega) (N+2)
    obtain ⟨p,q,p',q',g,l,lo,hi⟩ := hN (left^[N+2] d-1) (by omega)
    obtain ⟨e,w⟩ := left_edge H G A (x := left^[N+2] d) (fun s => by
      rw [← Function.iterate_add_apply]; exact all hd _ (by omega)) g l (by omega) (by omega)
    rw [e]
    exact ⟨p,q,q',l,g,w⟩
  obtain ⟨p,p',q',l,g,w⟩ := edge (Or.inl rfl)
  obtain ⟨u,u',v',m,f,z⟩ := edge (Or.inr rfl)
  refine no_constant H G A g l w 1 fun t => ?_
  have pr := left_pair hb hc h ne (t+(N+2))
  rw [Function.iterate_add_apply left t (N+2) b,Function.iterate_add_apply left t (N+2) c] at pr
  have g₁ := G.iter g l t
  have f₁ := G.iter f m t
  have s₁ := (G.shape g₁.2 g₁.1).resolve_left (not_le.mpr (w t))
  have s₂ := (G.shape f₁.2 f₁.1).resolve_left (not_le.mpr (z t))
  have par := pr.1 0
  simp only [Function.iterate_zero_apply] at par
  cases e : k (left^[t] (left^[N+2] b)-1) with
  | true => exact last_two s₁ e
  | false =>
    have o := last_two s₂ (by
      cases e' : k (left^[t] (left^[N+2] c)-1) with
      | true => rfl
      | false => exact (pr.2 (e.trans e'.symm)).elim)
    have w₁ := (kinds s₁).1
    have w₂ := (kinds s₂).1
    have m₁ := Nat.mod_two_of_bodd (left^[t] (left^[N+2] b))
    have m₂ := Nat.mod_two_of_bodd (left^[t] (left^[N+2] c))
    rw [par,← m₂] at m₁
    omega
end

lemma site_letter (h : At r x (x+1) y) : k y = k x := by
  have w := h.word
  rw [Nat.add_sub_cancel_left,seg_single,seg_single] at w
  simpa using w

/-- The witnesses of the right flank lie away from both placements. -/
theorem away_right (o : ∀ a b, a ≤ b → S a b → Other a b) (h : ceq b c) (ne : k b ≠ k c) (hd : d = b ∨ d = c)
    (s : S (right^[i] d) (right^[i] d+1)) (r : ℕ) :
    ∃ y, y ≠ right^[i] b ∧ y ≠ right^[i] c ∧ At r (right^[i] d) (right^[i] d+1) y := by
  obtain ⟨y,n,p⟩ := o _ _ (Nat.le_succ _) s r
  have l := site_letter p
  have q := (right_pair h ne i).2
  rcases hd with rfl | rfl
  · exact ⟨y,n,fun e => q (by rw [← l,e]),p⟩
  · exact ⟨y,fun e => q (by rw [← l,e]),n,p⟩

/-- The witness starts for the left flank, away from both placements of the site. -/
theorem away_left (o : ∀ a b, a ≤ b → S a b → Other a b) (hb : 3 ≤ b) (hc : 3 ≤ c) (h : ceq b c) (ne : k (b-1) ≠ k (c-1))
    (hd : d = b ∨ d = c) (s : S (left^[i] d-1) (left^[i] d)) (r : ℕ) :
    ∃ y, y ≠ left^[i] b-1 ∧ y ≠ left^[i] c-1 ∧ At r (left^[i] d-1) (left^[i] d) y := by
  obtain ⟨y,n,p⟩ := o _ _ (Nat.sub_le _ _) s r
  have g := left_iter_ge (show 3 ≤ d by omega) i
  have l : k y = k (left^[i] d-1) := by
    apply site_letter (r := r)
    rwa [Nat.sub_add_cancel (by omega)]
  have q := (left_pair hb hc h ne i).2
  rcases hd with rfl | rfl
  · exact ⟨y,n,fun e => q (by rw [← l,e]),p⟩
  · exact ⟨y,fun e => q (by rw [← l,e]),n,p⟩

#print axioms flank_right
#print axioms flank_left
#print axioms away_right
#print axioms away_left
end Kol.Pairs
