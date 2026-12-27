import GapChain

/-! signed-gaps, conclusion 1: the third prefix sum. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
variable {a b c d x y z r q n m N M B t i j u v a' b' c' d' : ℕ} {S : ℕ → ℕ → Prop}

/-- Prefix sums of the three gap words from cut b. -/
def IsD (b : ℕ) := P (b+1) = P b+1 ∧ P (b+2) = P b+3 ∧ P (b+3) = P b+5 ∧ P (b+4) = P b+6
def IsX (b : ℕ) := P (b+1) = P b+2 ∧ P (b+2) = P b+4 ∧ P (b+3) = P b+5 ∧ P (b+4) = P b+6
def IsY (b : ℕ) := P (b+1) = P b+1 ∧ P (b+2) = P b+2 ∧ P (b+3) = P b+4 ∧ P (b+4) = P b+6

lemma four_letters {e f g h : Bool} (w : seg b a' = [e,f,g,h]) :
    a' = b+4 ∧ k b = e ∧ k (b+1) = f ∧ k (b+2) = g ∧ k (b+3) = h := by
  have l := congrArg List.length w
  rw [length_seg] at l
  have l : a' = b+4 := by simp only [List.length_cons,List.length_nil] at l; omega
  subst l
  rw [seg_cons (by omega),seg_cons (by omega),seg_cons (by omega),seg_cons (by omega),
    show b+4 = b+1+1+1+1 by omega,seg_self] at w
  simp only [List.cons.injEq,and_true] at w
  exact ⟨rfl,w⟩

lemma sums (b : ℕ) : P (b+1) = P b+val (k b) ∧ P (b+2) = P (b+1)+val (k (b+1)) ∧
    P (b+3) = P (b+2)+val (k (b+2)) ∧ P (b+4) = P (b+3)+val (k (b+3)) :=
  ⟨P_succ b,P_succ (b+1),P_succ (b+2),P_succ (b+3)⟩

lemma isD (w : seg b a' = Gap.D) : a' = b+4 ∧ IsD b := by
  obtain ⟨e,p,q,r,s⟩ := four_letters w
  have := sums b
  rw [p,q,r,s] at this
  simp only [val,ite_true,Bool.false_eq_true,ite_false] at this
  unfold IsD
  omega

lemma isX (w : seg b a' = Gap.X) : a' = b+4 ∧ IsX b := by
  obtain ⟨e,p,q,r,s⟩ := four_letters w
  have := sums b
  rw [p,q,r,s] at this
  simp only [val,ite_true,Bool.false_eq_true,ite_false] at this
  unfold IsX
  omega

lemma isY (w : seg b a' = Gap.Y) : a' = b+4 ∧ IsY b := by
  obtain ⟨e,p,q,r,s⟩ := four_letters w
  have := sums b
  rw [p,q,r,s] at this
  simp only [val,ite_true,Bool.false_eq_true,ite_false] at this
  unfold IsY
  omega

lemma mod_of_bodd {e : Bool} (h : b.bodd = e) : b%2 = cond e 1 0 := by
  rw [Nat.mod_two_of_bodd,h]; cases e <;> rfl

/-- The transition table in terms of prefix sums. -/
theorem kinds (h : Shape b a') : a' = b+4 ∧ left a' = right b+4 ∧
    ((IsD b ∧ b%2 = 0 ∧ IsX (right b)) ∨ (IsD b ∧ b%2 = 1 ∧ IsY (right b)) ∨
     (IsX b ∧ b%2 = 0 ∧ IsD (right b)) ∨ (IsY b ∧ b%2 = 1 ∧ IsD (right b))) := by
  obtain ⟨w,w'⟩ := h
  have e : a' = b+4 := by
    rcases w with w | w | w
    · exact (isD w).1
    · exact (isX w).1
    · exact (isY w).1
  have e' : left a' = right b+4 := by
    rcases w' with w | w | w
    · exact (isD w).1
    · exact (isX w).1
    · exact (isY w).1
  refine ⟨e,e',?_⟩
  have g := gap_step (show b < a' by omega)
  rw [g] at w'
  rcases Gap.table w w' with ⟨p,c,q⟩ | ⟨p,c,q⟩ | ⟨p,c,q⟩ | ⟨p,c,q⟩ <;> rw [← g] at q
  · exact Or.inl ⟨(isD p).2,mod_of_bodd c,(isX q).2⟩
  · exact Or.inr (Or.inl ⟨(isD p).2,mod_of_bodd c,(isY q).2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨(isX p).2,mod_of_bodd c,(isD q).2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨(isY p).2,mod_of_bodd c,(isD q).2⟩))

section
variable (H : Sup S) (G : Good S M)
include H

lemma bare_pad (hx : 4 ≤ x) (s : S x x) : S (P x) (P x) :=
  H.sub _ _ _ _ (H.pad x x hx le_rfl s) (by unfold left; omega) le_rfl (by unfold right; omega)

lemma after_pad (hx : 4 ≤ x) (s : S x (x+1)) : S (right x) (right x+1) := by
  have := P_strictMono (show x < x+1 by omega)
  exact H.sub _ _ _ _ (H.pad x (x+1) hx (Nat.le_succ x) s) (by unfold left right; omega)
    (Nat.le_succ _) (by unfold right; omega)

lemma before_pad (hx : 5 ≤ x) (s : S (x-1) x) : S (left x-1) (left x) := by
  have := P_strictMono (show x-1 < x by omega)
  exact H.sub _ _ _ _ (H.pad (x-1) x (by omega) (by omega) s) (by unfold left; omega)
    (by omega) (by unfold left right; omega)

/-- A bare cut without supply is strictly inside a gap. -/
lemma Nx.bare (h : Nx S a b a' b') (lo : a ≤ x) (hi : x ≤ a') (no : ¬ S x x) :
    b < x ∧ x < a' := by
  refine ⟨?_,?_⟩ <;> by_contra! w
  · exact no (H.sub _ _ _ _ h.1.2.2.1 lo le_rfl w)
  · rw [show x = a' by omega] at no
    exact no (H.sub _ _ _ _ h.2.1.2.2.1 le_rfl le_rfl h.2.1.2.1)

include G

lemma Nx.after (h : Nx S a b a' b') (l : M ≤ a) (lo : a ≤ x) (hi : x ≤ a'+1)
    (no : ¬ S x (x+1)) : b ≤ x ∧ x < a' := by
  have := G.long h.2.1 (by have := h.2.2.1; omega)
  refine ⟨?_,?_⟩ <;> by_contra! w
  · exact no (H.sub _ _ _ _ h.1.2.2.1 lo (Nat.le_succ x) w)
  · exact no (H.sub _ _ _ _ h.2.1.2.2.1 w (Nat.le_succ x) (by omega))

omit H G in
lemma not_DX (h : IsD b) (g : IsX b) : False := by unfold IsD at h; unfold IsX at g; omega
omit H G in
lemma not_DY (h : IsD b) (g : IsY b) : False := by unfold IsD at h; unfold IsY at g; omega
omit H G in
lemma not_XY (h : IsX b) (g : IsY b) : False := by unfold IsX at h; unfold IsY at g; omega

lemma cube_step (h : Nx S a b a' b') (l : M ≤ a) (lo : b < x) (hi : x < a')
    (no : ¬ S (P x) (P x)) : right b < P x ∧ P x < left a' ∧
    ((IsD b ∧ (IsX (right b) ∨ IsY (right b)) ∧ x = b+2) ∨
     (IsD (right b) ∧ P x ≠ right b+2 ∧ ¬ IsD b)) := by
  have sh := (G.shape h l).resolve_left (by omega)
  obtain ⟨e,f,g⟩ := kinds sh
  have pl := P_mono (show a ≤ x by have := h.1.2.1; omega)
  have ps := P_strictMono hi
  have n := (G.pad h l).bare H (x := P x) (by unfold left; omega) (by unfold left; omega) no
  refine ⟨n.1,n.2,?_⟩
  rw [f] at n
  have r : right b = P b+1 := rfl
  have j : x = b+1 ∨ x = b+2 ∨ x = b+3 := by omega
  clear sh h ps pl no lo hi
  rcases g with ⟨g,_,g'⟩ | ⟨g,_,g'⟩ | ⟨g,_,g'⟩ | ⟨g,_,g'⟩
  · obtain ⟨s1,s2,s3,_⟩ := g
    refine Or.inl ⟨⟨s1,s2,s3,by assumption⟩,Or.inl g',?_⟩
    rcases j with rfl | rfl | rfl <;> omega
  · obtain ⟨s1,s2,s3,_⟩ := g
    refine Or.inl ⟨⟨s1,s2,s3,by assumption⟩,Or.inr g',?_⟩
    rcases j with rfl | rfl | rfl <;> omega
  · refine Or.inr ⟨g',?_,fun d => not_DX d g⟩
    obtain ⟨s1,s2,s3,_⟩ := g
    rcases j with rfl | rfl | rfl <;> omega
  · refine Or.inr ⟨g',?_,fun d => not_DY d g⟩
    obtain ⟨s1,s2,s3,_⟩ := g
    rcases j with rfl | rfl | rfl <;> omega

/-- Conclusion 1, main clause. -/
theorem third_sum : ∃ N, ∀ x ≥ N, S (P^[3] x) (P^[3] x) := by
  obtain ⟨N,hN⟩ := G.between
  refine ⟨N+4,fun x hx => ?_⟩
  by_contra no
  have p1 := le_P x
  have p2 := le_P (P x)
  have n2 : ¬ S (P (P x)) (P (P x)) := fun s => no (bare_pad H (by omega) s)
  have n1 : ¬ S (P x) (P x) := fun s => n2 (bare_pad H (by omega) s)
  have n0 : ¬ S x x := fun s => n1 (bare_pad H (by omega) s)
  obtain ⟨a,b,a',b',h,l,lo,hi⟩ := hN x (by omega)
  have i0 := h.bare H lo hi.le n0
  obtain ⟨u1,v1,s1⟩ := cube_step H G h l i0.1 i0.2 n1
  have h1 := G.pad h l
  have a4 := h.1.1
  have g1 := left_grows (show 3 ≤ a by omega)
  obtain ⟨u2,v2,s2⟩ := cube_step H G h1 (by omega) u1 v1 n2
  have h2 := G.pad h1 (by omega)
  have g2 := left_grows (show 3 ≤ left a by omega)
  obtain ⟨_,_,s3⟩ := cube_step H G h2 (by omega) u2 v2 no
  rcases s1 with ⟨_,k1,_⟩ | ⟨d1,p1,_⟩
  · rcases s2 with ⟨d2,_,_⟩ | ⟨d2,p2,_⟩
    · rcases k1 with k1 | k1
      · exact not_DX d2 k1
      · exact not_DY d2 k1
    · rcases s3 with ⟨_,_,p3⟩ | ⟨_,_,n3⟩
      · exact p2 p3
      · exact n3 d2
  · rcases s2 with ⟨_,_,p⟩ | ⟨_,_,n⟩
    · exact p1 p
    · exact n d1

/-- Conclusion 1, orbits. -/
theorem orbit_sums (hx : 2 ≤ x) : ∃ I, ∀ i ≥ I, S (P^[i] x) (P^[i] x) := by
  obtain ⟨N,hN⟩ := third_sum H G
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
end
#print axioms third_sum
#print axioms orbit_sums
end Kol.Pairs
