import RayTree

namespace Kol.Rays
open Kol.Strips Kol.Seeds Filter
variable {x y z : Ray} {C F K : Set Ray} {m n h b : ℕ}
variable {U : Ultrafilter ℕ} {A : ℕ → ℕ → Prop}

lemma avoid (fin : K.Finite) (cl : Closed (Limit U A) K) :
    ∃ N, ∀ n ≥ N, ∀ᶠ j in U, ∀ w ∈ K, ∀ d, ∀ i, A j i →
      Near n (mark i) (move d w) → move d w ∈ K := by
  have aux (w) (hw : w ∈ K) (d) :
      ∃ N, ∀ n ≥ N, ∀ᶠ j in U, ∀ i, A j i →
        Near n (mark i) (move d w) → move d w ∈ K := by
    by_cases t : move d w ∈ Limit U A
    · exact ⟨0,fun _ _ => Eventually.of_forall fun _ _ _ _ => cl _ hw d t⟩
    unfold Limit at t
    change ¬ (∀ n, ∀ᶠ j in U, ∃ i, A j i ∧ Near n (mark i) (move d w)) at t
    obtain ⟨N,l⟩ := not_forall.mp t
    refine ⟨N,?_⟩
    intro n hn
    filter_upwards [Ultrafilter.eventually_not.mpr l] with j hj i p q
    exact (hj ⟨i,p,q.down hn⟩).elim
  obtain ⟨N,h⟩ := uniform fin (fun w d n => ∀ᶠ j in U, ∀ i, A j i →
        Near n (mark i) (move d w) → move d w ∈ K) aux
  refine ⟨N,?_⟩
  intro n hn
  apply (eventually_all_finite fin).mpr
  intro w hw
  exact eventually_all.mpr (h n hn w hw)

lemma path (a : ℕ) (hz : z ∈ K) (p : Near n (mark a) z)
    (t : ∀ w ∈ K, ∀ d, ∀ i, Band a i → Near n (mark i) (move d w) → move d w ∈ K) :
    ∀ i, Band a i → ∃ w ∈ K, Near n (mark i) w := by
  rintro i ⟨lo,hi⟩
  induction i, lo using Nat.le_induction with
  | base => exact ⟨z,hz,p⟩
  | succ i l ih =>
    obtain ⟨w,hw,b⟩ := ih (by omega)
    have q := b.moveEq (false,Kol.k i)
    rw [forward] at q
    exact ⟨_,t w hw _ (i+1) ⟨by omega,hi⟩ q,q⟩

lemma long (inf : InfiniteMarks) (U : Ultrafilter ℕ) (f : ℕ → ℕ)
    (late : ∀ M, ∀ᶠ j in U, M ≤ f j) :
    ∃ C, Large C ∧ C ⊆ Limit U (fun j => Band (f j)) := by
  classical
  let T (j : ℕ) := Band (f j)
  obtain ⟨z,p⟩ := select U (fun j => mark (f j))
    (fun i h => ⟨f i,Near.refl _ _⟩)
  have hz : z ∈ Limit U T := fun n => (p n).mono fun j q =>
    ⟨f j,⟨le_rfl,le_P _⟩,q⟩
  let K := comp (Limit U T) z
  have sub : K ⊆ Limit U T := inside hz
  refine ⟨K,⟨?_,connected _ _,?_⟩,sub⟩
  · intro fin
    obtain ⟨h,B,b⟩ := width inf fin.toFinset.card
    obtain ⟨N,t⟩ := avoid fin (sealed _ _)
    obtain ⟨j,l,q,r⟩ := ((late B).and ((p (N+h)).and (t (N+h) (by omega)))).exists
    have cover := path (f j) (root (Limit U T) z) q r
    have small : labels (f j) h ⊆ fin.toFinset.image (fun w => w h) := by
      intro w hw
      obtain ⟨i,e,rfl⟩ := label_iff.mp hw
      obtain ⟨u,v,g⟩ := cover i e
      exact Finset.mem_image.mpr ⟨u,fin.mem_toFinset.mpr v,(g h (by omega)).symm⟩
    exact (b _ l).not_ge ((Finset.card_le_card small).trans Finset.card_image_le)
  · intro w hw n
    obtain ⟨_,i,_,e⟩ := (sub hw n).exists
    exact ⟨i,e⟩

theorem everyStrip (inf : InfiniteMarks) (b : ℕ) :
    ∃ H B, ∀ a ≥ B, Strips.Tree H b (Band a) := by
  by_contra! bad
  choose f t using fun i => bad i i
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have late (M : ℕ) : ∀ᶠ j in U, M ≤ j := (eventually_ge_atTop M).filter_mono hU
  obtain ⟨C,l,r⟩ := long inf U f (fun M => (late M).mono fun j e => e.trans (t j).1)
  obtain ⟨H,q⟩ := trees l r b
  obtain ⟨j,p,s⟩ := (q.and (late H)).exists
  exact (t j).2 (higher p s)

#print axioms everyStrip
end Kol.Rays
