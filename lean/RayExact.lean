import RayLocal

namespace Kol.Rays
open Kol.Strips Kol.Seeds Finset
variable {a n : ℕ}

def shift (z : Ray) : Ray := fun i => (z (i+1)).tail

lemma shiftMark (x i : ℕ) : shift (mark x) i = mark (P x) i := by
  simp [shift,mark,phs_succ]

lemma distinguish (F : Finset Ray) : ∃ n, ∀ x ∈ F, ∀ y ∈ F, Near n x y → x = y := by
  obtain ⟨n,p⟩ := threshold (F ×ˢ F).finite_toSet
    (fun xy k => Near k xy.1 xy.2 → xy.1 = xy.2) (by
      rintro ⟨x,y⟩ _
      by_cases e : x = y
      · exact ⟨0,fun _ _ _ => e⟩
      obtain ⟨i,h⟩ := separate e
      exact ⟨i,fun _ l q => (h (q.down l)).elim⟩)
  exact ⟨n,fun x l y r => p n le_rfl (x,y) (mem_product.mpr ⟨l,r⟩)⟩

lemma walk (f : ℕ → Ray) (step : ∀ x, a ≤ x → x < P a →
    f (x+1) = move (false,Kol.k x) (f x)) (p : Near n (mark a) (f a)) :
    ∀ x, Band a x → Near n (mark x) (f x) := by
  rintro x ⟨l,r⟩
  induction x,l using Nat.le_induction with
  | base => exact p
  | succ x h ih =>
    rw [step x h r,← forward x]
    exact (ih (by omega)).moveEq _

lemma exactWalk (f : ℕ → Ray) (step : ∀ x, a ≤ x → x < P a →
    f (x+1) = move (false,Kol.k x) (f x)) (last : f (P a) = shift (f a))
    (near : Near 1 (mark a) (f a)) (real : Realized (f a)) :
    ∀ x, Band a x → mark x = f x := by
  have all (n : ℕ) : Near n (mark a) (f a) := by
    induction n with
    | zero => exact near.down (by decide)
    | succ n ih =>
      have e := walk f step ih (P a) ⟨le_P _,le_rfl⟩ n le_rfl
      rw [last] at e
      obtain ⟨j,h⟩ := real (n+1)
      have q := (near 1 le_rfl).trans (h 1 (by omega)).symm
      have d : (f a) (n+1) = mark j (n+1) := (h _ le_rfl).symm
      unfold shift at e
      rw [d] at e
      simp only [mark,phs_succ,List.tail_cons] at e q
      have b := (List.cons.inj q).1
      intro i l
      by_cases u : i = n+1
      · rw [u,d]
        simp only [mark,phs_succ,b,e]
      exact ih _ (by omega)
  intro x hx
  exact funext fun i => walk f step (all i) x hx i le_rfl

theorem exactLabels (R L G b : ℕ) : ∃ (F : Finset Ray) (B : ℕ), ∀ a ≥ B, ∀ H ≥ B,
    SparseStrip a R L G H b → ∀ x, Band a x → mark x ∈ F := by
  classical
  obtain ⟨F,h⟩ := finiteLabels R L G b
  obtain ⟨n,t⟩ := distinguish (reach F 1 ∪ F.image shift)
  have sub (z : Ray) (hz : z ∈ F) : z ∈ reach F 1 ∪ F.image shift := by
    rw [reach]; exact mem_union_left _ (mem_union_left _ hz)
  obtain ⟨N,u⟩ := threshold F.finite_toSet (fun z k =>
      (∃ a, Near k (mark a) z) → Realized z) (by
    intro z _
    by_cases r : Realized z
    · exact ⟨0,fun _ _ _ => r⟩
    unfold Realized at r
    push Not at r
    obtain ⟨m,q⟩ := r
    exact ⟨m,fun _ l ⟨i,e⟩ => (q i (e.down l)).elim⟩)
  obtain ⟨B,p⟩ := h (N+n+1)
  refine ⟨F,B,?_⟩
  intro a l H r s
  choose! f m e using p a l H r s
  have lo : Band a a := ⟨le_rfl,le_P _⟩
  have hi : Band a (P a) := ⟨le_P _,le_rfl⟩
  have step (x) (g : a ≤ x) (j : x < P a) : f (x+1) = move (false,Kol.k x) (f x) := by
    have y : Band a x := ⟨g,j.le⟩
    have z : Band a (x+1) := ⟨by omega,j⟩
    apply t _ (sub _ (m _ z)) _ (mem_union_left _ ?_)
    · have q := (e _ y).moveEq (false,Kol.k x)
      rw [forward] at q
      exact ((e _ z).symm.trans q).down (by omega)
    · rw [reach]
      exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_univ _,mem_image_of_mem _ (m _ y)⟩)
  have last : f (P a) = shift (f a) := by
    apply t _ (sub _ (m _ hi)) _ (mem_union_right _ (mem_image_of_mem _ (m _ lo)))
    intro i g
    rw [← e _ hi i (by omega),← shiftMark]
    exact congrArg List.tail (e _ lo (i+1) (by omega))
  intro x hx
  rw [exactWalk f step last ((e a lo).down (by omega)) (u _ (by omega) _ (m a lo) ⟨a,e a lo⟩) x hx]
  exact m x hx

#print axioms exactLabels
end Kol.Rays
