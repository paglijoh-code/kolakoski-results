import RayBase

/-! A finite component traps every sufficiently close path. -/
namespace Kol.Rays
open Kol.Strips Filter
variable {x y z : Ray} {C F K : Set Ray} {m n h b : ℕ}

def Closed (F C : Set Ray) := ∀ x ∈ C, ∀ d, move d x ∈ F → move d x ∈ C
def Connected (C : Set Ray) := ∀ S : Set Ray, Closed C S → ∀ x ∈ C, x ∈ S → C ⊆ S
def comp (F : Set Ray) (x : Ray) := {y | ∀ S, Closed F S → x ∈ S → y ∈ S}

lemma inside (h : x ∈ F) : comp F x ⊆ F := fun _ t => t F (fun _ _ _ s => s) h
lemma root (F : Set Ray) (x : Ray) : x ∈ comp F x := fun _ _ t => t
lemma sealed (F : Set Ray) (x : Ray) : Closed F (comp F x) :=
  fun y h d t S p q => p y (h S p q) d t

lemma connected (F : Set Ray) (x : Ray) : Connected (comp F x) := by
  intro S p y hy ys
  have part : Closed F (comp F x ∩ S) := by
    rintro z ⟨h,t⟩ d q
    have e := sealed F x z h d q
    exact ⟨e,p z t d e⟩
  have rev : Closed F (comp F x \ S) := by
    rintro z ⟨h,t⟩ d q
    have e := sealed F x z h d q
    refine ⟨e,fun k => t ?_⟩
    have g := p _ k (!d.1,d.2) (by rw [inverse]; exact h)
    rwa [inverse] at g
  have h : x ∈ S := by
    by_contra bad
    exact (hy _ rev ⟨root F x,bad⟩).2 ys
  exact fun z hz => (hz _ part ⟨root F x,h⟩).2

def Acc (C : Set Ray) := {z | ∀ n, {x | x ∈ C ∧ Near n x z}.Infinite}

lemma cluster (inf : C.Infinite) (good : ∀ x ∈ C, Realized x) :
    ∃ z, z ∈ Acc C := by
  let f := Set.Infinite.natEmbedding C inf
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨z,p⟩ := select U (fun i => (f i).val) (fun i => good _ (f i).property)
  refine ⟨z,?_⟩
  intro n fin
  have inj : Function.Injective (fun i => (f i).val) :=
    fun i j e => f.injective (Subtype.ext e)
  have b := (fin.preimage inj.injOn).bddAbove
  obtain ⟨M,h⟩ := b
  have late : ∀ᶠ i in U, M < i := (eventually_gt_atTop M).filter_mono hU
  obtain ⟨i,q,r⟩ := (late.and (p n)).exists
  exact q.not_ge (h (show (f i).val ∈ {x | x ∈ C ∧ Near n x z} from ⟨(f i).property,r⟩))

lemma occurs (p : z ∈ Acc C) (n : ℕ) (fin : K.Finite) :
    ∃ x ∈ C, x ∉ K ∧ Near n x z := by
  by_contra! fail
  apply p n
  apply fin.subset
  rintro x ⟨h,t⟩
  by_contra ne
  exact fail x h ne t

lemma realizedAcc (good : ∀ x ∈ C, Realized x) (p : z ∈ Acc C) : Realized z := by
  intro n
  obtain ⟨x,h,_,t⟩ := occurs p n Set.finite_empty
  obtain ⟨i,q⟩ := good x h n
  exact ⟨i,q.trans t⟩

lemma refuse (h : z ∉ Acc C) :
    ∃ N, ∀ n ≥ N, ∀ x ∈ C, Near n x z → x = z := by
  have t : ∃ k, {x | x ∈ C ∧ Near k x z}.Finite := by
    by_contra! bad
    exact h bad
  obtain ⟨k,fin⟩ := t
  obtain ⟨N,q⟩ := isolated (K := {x | x ∈ C ∧ Near k x z} \ {z}) fin.sdiff (x := z) (by simp)
  refine ⟨max k N,?_⟩
  intro n hn x p e
  by_contra ne
  exact q n (by omega) x ⟨⟨p,e.down (by omega)⟩,ne⟩ e.symm

#print axioms cluster
end Kol.Rays
