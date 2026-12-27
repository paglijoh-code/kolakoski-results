import RaySpace

namespace Kol.Strips
open Finset
variable {x y k b R L G H : ℕ}

lemma repeatKey {α : Type} [Finite α] (f : ℕ → α) :
    ∃ B, ∀ x ≥ B, ∀ N, ∃ y ≥ N, f y = f x := by
  classical
  let _ := Fintype.ofFinite α
  have aux (c : α) : ∃ B, ∀ x ≥ B, f x = c → ∀ N, ∃ y ≥ N, f y = c := by
    by_cases e : ∀ N, ∃ y ≥ N, f y = c
    · exact ⟨0,fun _ _ _ => e⟩
    push Not at e
    obtain ⟨N,q⟩ := e
    exact ⟨N,fun x l t => (q x l t).elim⟩
  choose u t using aux
  exact ⟨univ.sup u,fun x h => t _ x ((le_sup (mem_univ _)).trans h) rfl⟩

lemma repeatWords (H L : ℕ) :
    ∃ B, ∀ x ≥ B, ∀ N, ∃ y ≥ N, phs H y = phs H x ∧ seg y (y+L) = seg x (x+L) := by
  let f (x : ℕ) : Label H × Label L := (label H x,⟨seg x (x+L),by rw [length_seg]; omega⟩)
  obtain ⟨B,h⟩ := repeatKey f
  refine ⟨B,?_⟩
  intro x l N
  obtain ⟨y,r,q⟩ := h x l N
  exact ⟨y,r,congrArg (fun z => z.1.val) q,congrArg (fun z => z.2.val) q⟩

def Simul (x R L k : ℕ) := ∀ N, ∃ d > 0, N ≤ x+d ∧
    ∀ j < R, Split (x+j) (x+j+d) k ∧ seg (x+j) (x+j+L) = seg (x+j+d) (x+j+d+L)

lemma across (xy : x < y) (p : Split x y k) (e : seg x (x+(L+R)) = seg y (y+(L+R))) :
    ∀ j < R, Split (x+j) (x+j+(y-x)) k ∧
      seg (x+j) (x+j+L) = seg (x+j+(y-x)) (x+j+(y-x)+L) := by
  have q : Hit x (x+(L+R)) (y-x) k := by
    rw [Hit,Split,Nat.add_sub_of_le xy.le]
    exact ⟨⟨by omega,by rw [Nat.add_sub_of_le xy.le,show x+(L+R)+(y-x) = y+(L+R) by omega,e],
      by rw [Nat.add_sub_of_le xy.le,p.1]⟩,p⟩
  intro j h
  refine ⟨q.atCut (by omega) (by omega),?_⟩
  rw [show x+j+(y-x)+L = x+j+L+(y-x) by omega]
  exact (q.1.inner (by omega) (by omega) (by omega)).eq

def Simultaneous := ∀ b R L G : ℕ, 0 < b → 0 < R →
  ∃ H ≥ G, ∃ B, ∀ a ≥ B, ∃ x ≥ a, x+R ≤ P a ∧
    ∃ T : Finset ℕ, T.card = b ∧ ∀ k ∈ T, G ≤ k ∧ k < H ∧ Simul x R L k

theorem simultaneous (inf : InfiniteMarks) : Simultaneous := by
  intro b R L G hb hr
  obtain ⟨H,B,t⟩ := orderedCopies inf (show 0 < L+R by omega) hb (show 0 < 1 by decide) G 1 Unit
  obtain ⟨C,q⟩ := repeatWords H (L+R)
  refine ⟨H+G,by omega,B+C,?_⟩
  intro a ha
  obtain ⟨S,g,_,x,l,T,sz,_,p⟩ := t a (by omega) (fun _ => ())
  obtain ⟨lo,hi⟩ := g.room x l
  refine ⟨x,lo,by omega,T,sz,?_⟩
  intro k hk
  obtain ⟨kg,kh,V,m,v⟩ := p k hk
  obtain ⟨y,r⟩ := card_pos.mp m
  obtain ⟨u,xy,w⟩ := v y r
  refine ⟨kg,by omega,?_⟩
  intro N
  obtain ⟨z,hz,e,f⟩ := q y (by omega) (N+y)
  have eq : Split x z k := ⟨w.1.trans (Ages.truncBits kh.le e.symm),
    fun d => w.2 (d.trans (Ages.truncBits kh e))⟩
  exact ⟨z-x,by omega,by omega,across (by omega) eq ((g.letters x l y u).trans f.symm)⟩

theorem simultaneousIff : InfiniteMarks ↔ Simultaneous := by
  refine ⟨simultaneous,?_⟩
  intro s
  unfold InfiniteMarks
  by_contra! fin
  let T := Set.range mark
  have aux (p : T × T) : ∃ n, p.1.val n = p.2.val n → p.1 = p.2 := by
    by_cases h : p.1 = p.2
    · exact ⟨0,fun _ => h⟩
    have : ∃ n, p.1.val n ≠ p.2.val n := by
      by_contra! e
      exact h (Subtype.ext (funext e))
    obtain ⟨n,l⟩ := this
    exact ⟨n,fun e => (l e).elim⟩
  choose n h using aux
  let _ := Fintype.ofFinite (T × T)
  let G := univ.sup n
  obtain ⟨H,_,B,p⟩ := s 1 1 0 G (by decide) (by decide)
  obtain ⟨x,_,_,V,r,q⟩ := p B le_rfl
  obtain ⟨k,l⟩ := card_pos.mp (show 0 < V.card by omega)
  obtain ⟨g,_,t⟩ := q k l
  obtain ⟨d,_,_,z⟩ := t 0
  obtain ⟨eq,ne⟩ := (z 0 (by decide)).1
  let w : T × T := (⟨mark x,x,rfl⟩,⟨mark (x+d),x+d,rfl⟩)
  have e := h w (Ages.truncBits ((le_sup (mem_univ w)).trans g) eq)
  exact ne (congrArg (fun u : T => u.val (k+1)) e)

#print axioms simultaneousIff
end Kol.Strips
