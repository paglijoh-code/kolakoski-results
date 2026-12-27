import RayExact
import FiniteCover

namespace Kol.Rays
open Kol.Strips Kol.Ages Kol.Seeds Finset
variable {a i j x : ℕ}

def rowData (i : ℕ) : Set (Bool × Ray) :=
  {p | ∃ x, Row i x ∧ p = (Kol.k x,mark x)}

lemma covers_iff : Covers i j ↔ rowData i ⊆ rowData j := by
  constructor
  · rintro h _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,e,f⟩ := h x hx
    exact ⟨y,hy,Prod.ext e (funext f)⟩
  intro h x hx
  obtain ⟨y,hy,e⟩ := h (show (Kol.k x,mark x) ∈ rowData i from ⟨x,hx,rfl⟩)
  exact ⟨y,hy,(Prod.mk.inj e).1,fun n => congrFun (Prod.mk.inj e).2 n⟩

lemma sameNext (p : rowData i = rowData j) : rowData (i+1) = rowData (j+1) :=
  Set.Subset.antisymm (covers_iff.mp (covers_iff.mpr p.subset).next)
    (covers_iff.mp (covers_iff.mpr p.symm.subset).next)

def prepend (c : Bool) (z : Ray) : Ray
  | 0 => []
  | n+1 => c :: z n

lemma before (r : Row i a) (h : Row i x) (l : x < a) :
    Band a (P x) ∧ mark x = prepend x.bodd (mark (P x)) := by
  have b := P_mono h.1
  rw [← u_succ] at b
  refine ⟨⟨r.2.le.trans b,P_mono l.le⟩,?_⟩
  funext n
  cases n with
  | zero => rfl
  | succ n => exact phs_succ n x

theorem periodic {F : Finset Ray}
    (p : ∀ B, ∃ a ≥ B, ∀ x, Band a x → mark x ∈ F) :
    ¬ InfiniteMarks ∧ ∃ i j, i < j ∧ ∀ n, rowData (i+n) = rowData (j+n) := by
  classical
  let T := F ∪ univ.biUnion (fun c : Bool => F.image (prepend c))
  let V := (univ : Finset Bool) ×ˢ T
  have existsRow (n) : ∃ i ≥ n, rowData i ⊆ (V : Set (Bool × Ray)) := by
    obtain ⟨a,l,q⟩ := p (Kol.u n+2)
    obtain ⟨i,r⟩ := rowAt (show 2 ≤ a by omega)
    have low : n ≤ i := by
      have := (strictMono_nat_of_lt_succ u_lt_succ).lt_iff_lt.mp
        ((Nat.le_add_right _ _).trans l |>.trans_lt r.2)
      omega
    refine ⟨i,low,?_⟩
    rintro _ ⟨x,h,rfl⟩
    refine mem_product.mpr ⟨mem_univ _,?_⟩
    by_cases e : x < a
    · obtain ⟨b,g⟩ := before r h e
      rw [g]
      exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_univ _,mem_image_of_mem _ (q _ b)⟩)
    have b := P_mono r.1
    rw [← u_succ] at b
    exact mem_union_left _ (q x ⟨le_of_not_gt e,h.2.le.trans b⟩)
  choose f l r using existsRow
  let tag (n : ℕ) : Set (↥V) := {p | p.val ∈ rowData (f n)}
  obtain ⟨B,q⟩ := repeatKey tag
  obtain ⟨k,h,e⟩ := q B le_rfl (f B+1)
  have lt := h.trans (l k)
  have same : rowData (f B) = rowData (f k) := by
    ext z
    by_cases g : z ∈ V
    · exact (Set.ext_iff.mp e ⟨z,g⟩).symm
    exact iff_of_false (fun m => g (r B m)) (fun m => g (r k m))
  refine ⟨finiteFromRows lt (covers_iff.mpr same.symm.subset),f B,f k,lt,?_⟩
  intro n
  induction n with
  | zero => exact same
  | succ n ih => exact sameNext ih

theorem sparseTail (R L G b : ℕ) (p : ∀ B, ∃ a ≥ B, ∃ H ≥ B, SparseStrip a R L G H b) :
    ¬ InfiniteMarks ∧ ∃ A, ∀ x ≥ A, ∀ B, ∃ y ≥ B, Tie x y := by
  obtain ⟨F,N,t⟩ := exactLabels R L G b
  have finite := (periodic (F := F) (by
    intro B
    obtain ⟨a,l,H,r,s⟩ := p (N+B)
    exact ⟨a,by omega,t a (by omega) H (by omega) s⟩)).1
  obtain ⟨A,_,q⟩ := finiteTail finite
  exact ⟨finite,A,q⟩

#print axioms periodic
#print axioms sparseTail
end Kol.Rays
