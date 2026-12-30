import FcOrd

/-! results/structure/finite-covers: Lemma 2 in the words of the note, and the reduction of
continuous labels to labels of words. -/
namespace Kol.Fc
open Set

section
variable {p n : ℕ}

/-- The word avb is in L. -/
def Ed (v : Wd p (p+1) n) (a b : Bool) : Prop :=
  ∃ x ∈ X p (p+1), (∀ i : Fin n, v.1 i = x ((i:ℕ):ℤ)) ∧ x (-1) = a ∧ x n = b

/-- The left letters of v, tagged `inl`, and its right letters, tagged `inr`. -/
def Lt (v : Wd p (p+1) n) : Bool ⊕ Bool → Prop
  | .inl a => ∃ b, Ed v a b
  | .inr b => ∃ a, Ed v a b

/-- The extension graph E(v): bipartite, with an edge a–b when avb ∈ L. -/
def EE (v : Wd p (p+1) n) : SimpleGraph {s // Lt v s} :=
  SimpleGraph.fromRel fun s t => ∃ a b, s.1 = .inl a ∧ t.1 = .inr b ∧ Ed v a b

lemma ed_adj {v : Wd p (p+1) n} {a b : Bool} (h : Ed v a b) :
    (EE v).Adj ⟨.inl a,b,h⟩ ⟨.inr b,a,h⟩ := by
  rw [EE,SimpleGraph.fromRel_adj]
  refine ⟨fun e => ?_,.inl ⟨a,b,rfl,rfl,h⟩⟩
  have := congrArg Subtype.val e
  simp at this

/-- **Lemma 2.** If q = p+1, then E(v) is connected for every v ∈ L. -/
theorem lemma2 (hp : 1 ≤ p) (v : Wd p (p+1) n) : (EE v).Connected := by
  have key {a b a' b' : Bool} (h : Ed v a b) (h' : Ed v a' b') :
      (EE v).Reachable ⟨.inl a,b,h⟩ ⟨.inr b',a',h'⟩ := by
    by_cases ea : a = a'
    · subst ea; exact (ed_adj h').reachable
    by_cases eb : b = b'
    · subst eb; exact (ed_adj h).reachable
    obtain ⟨x,hx,x1,x2,x3⟩ := id h
    obtain ⟨y,hy,y1,y2,y3⟩ := id h'
    obtain ⟨z,hz,z1,z2⟩ := cross hp n 0 n x y (by simp) hx hy (fun t t0 t1 => by
      have a := x1 ⟨t.toNat,by omega⟩
      have b := y1 ⟨t.toNat,by omega⟩
      rw [a] at b
      simpa [Int.toNat_of_nonneg t0] using b) (by simpa [x2,y2] using ea) (by rwa [x3,y3])
    have zz (i : Fin n) : v.1 i = z ((i:ℕ):ℤ) := by
      rw [x1,z1 _ (by omega) (by exact_mod_cast i.2)]
    rcases z2 with ⟨u,w⟩ | ⟨u,w⟩
    · have g : Ed v a b' := ⟨z,hz,zz,by simpa [x2] using u,by rw [w,y3]⟩
      exact (ed_adj g).reachable
    · have g : Ed v a' b := ⟨z,hz,zz,by simpa [y2] using u,by rw [w,x3]⟩
      exact ((ed_adj h).reachable.trans (ed_adj g).reachable.symm).trans (ed_adj h').reachable
  have : Nonempty {s // Lt v s} := by
    obtain ⟨x,hx,h⟩ := v.2
    exact ⟨⟨.inl (x (-1)),x n,x,hx,h,rfl,rfl⟩⟩
  refine ⟨?_⟩
  rintro ⟨a | b,c,h⟩ ⟨a' | b',c',h'⟩
  · exact (key h h').trans (ed_adj h').reachable.symm
  · exact key h h'
  · exact ((ed_adj h).reachable.symm.trans (key h h')).trans (ed_adj h').reachable.symm
  · exact (ed_adj h).reachable.symm.trans (key h h')
end

/-- Any continuous φ: X → Sym(m) has the form φ(x[0,n]) after conjugation by a power of S. -/
theorem conj_label {p q : ℕ} (hp : 1 ≤ p) (hq : p < q) {I : Type*} [TopologicalSpace I]
    [DiscreteTopology I] {φ : X p q → Equiv.Perm I} (h : IsLocallyConstant φ) :
    ∃ (n N : ℕ) (f : Wd p q (n+1) → Equiv.Perm I), ∀ z,
      Tp f (((Sx p q^N)⁻¹) z.1,z.2) = (((Sx p q^N)⁻¹) (cov (Sx p q) φ h z).1,
        (cov (Sx p q) φ h z).2) := by
  have := X_compact hp hq
  let t : TopologicalSpace (Equiv.Perm I) := ⊥
  have : DiscreteTopology (Equiv.Perm I) := ⟨rfl⟩
  obtain ⟨N,hN⟩ := (rowBas (X p q)).unif h.continuous
  choose g hg using fun v : Wd p q (N+N+1) => exists_win v (-(N:ℤ))
  have a (x : X p q) : φ (g (win x (-N) (N+N+1))) = φ x := by
    refine hN _ _ fun i i1 i2 => ?_
    have := win_iff.1 (hg (win x (-N) (N+N+1))) (i+N).toNat (by omega)
    rwa [show -(N:ℤ)+((i+N).toNat : ℤ) = i by omega] at this
  have b (x : X p q) (m : ℕ) : win (((Sx p q^N)⁻¹) x) 0 m = win x (-N) m := by
    have c := sh_iter N (((Sx p q^N)⁻¹) x) (-N) m
    rw [← hpow,← Homeomorph.mul_apply,mul_inv_cancel,neg_add_cancel] at c
    exact c.symm
  refine ⟨N+N,N,fun v => φ (g v),fun z => ?_⟩
  rw [Tp_apply]
  refine Prod.ext ?_ ?_
  · change (Sx p q*(Sx p q^N)⁻¹) z.1 = ((Sx p q^N)⁻¹*Sx p q) z.1
    rw [((Commute.refl (Sx p q)).pow_right N).inv_right.eq]
  · dsimp only
    rw [b,a]; rfl

end Kol.Fc
#print axioms Kol.Fc.lemma2
#print axioms Kol.Fc.conj_label
