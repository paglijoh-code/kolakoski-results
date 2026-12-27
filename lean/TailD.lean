import TailSmooth
import KolakoskiCore.FCThmA

/-! The two-sided formulation of three-predecessors Lemma 1(a–c) and Theorem D. -/
namespace Kol.TailTwo
open Kol.Seeds Kol.DB Kol.FC

def Lang (v : Word) := ∃ x, InX x ∧ ∃ p, zseg x p v.length = v

lemma middle {x : ℤ → Bool} {p : ℤ} {u v : Word} {n : ℕ}
    (eq : zseg x p n = u) (sub : v <:+: u) : ∃ q, zseg x q v.length = v := by
  obtain ⟨a,b,rfl⟩ := sub
  have e := congrArg List.length eq
  simp only [length_zseg,List.length_append] at e
  rw [e,zseg_add,zseg_add] at eq
  have l := (List.append_inj eq (by simp)).1
  exact ⟨_,(List.append_inj l (by simp)).2⟩

lemma window {x : ℤ → Bool} {p q : ℤ} {n m : ℕ} (l : p ≤ q) (r : q+m ≤ p+n) :
    zseg x q m <:+: zseg x p n := by
  let a := (q-p).toNat
  have e : n = a + (m + (n-a-m)) := by unfold a; omega
  conv => rhs; rw [e,zseg_add,zseg_add,show p+(a:ℤ) = q by unfold a; omega]
  exact ⟨_,_,List.append_assoc _ _ _⟩

lemma of_smooth {v : Word} (hv : Smooth v) : Lang v := by
  induction n : v.length using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases e : v = []
    · have x := (limW_InX (s := (FC.w "11212",FC.w "21211")) (by decide)).1
      exact ⟨_,x,0,by simp [e,zseg]⟩
    obtain ⟨lt,c,f⟩ := Dek.smooth_infix_E hv e
    obtain ⟨y,hy,p,w⟩ := ih _ (lt.trans_eq n) (Dek.smooth_Dw hv) rfl
    let z := fun i : ℤ => y (p-1+i)
    let m := (Dw v).length
    have g : zseg z 0 (m+2) = y (p-1) :: Dw v ++ [y (p+m)] := by
      rw [zseg_cons,zseg_add z _ m 1]
      have a : zseg z (0+1) m = Dw v := by
        rw [← w] -- replace the word on the right
        exact zseg_congr fun i _ => by unfold z; congr 1; omega
      rw [a]
      simp [zseg,z]
      congr 1
      omega
    have hz : InX z := hy.translate (p-1)
    have hx := hz.down (expZ_Ex c z)
    have k := E_cs c z (a := (m+2:ℕ)) (by omega)
    rw [cs,Int.toNat_natCast,g] at k
    exact ⟨_,hx,middle k.symm (f _ _)⟩

lemma cover_run {v : Word} (h : Lang v) :
    ∃ u c, Lang u ∧ v <:+: E c u := by
  obtain ⟨x,hx,p,e⟩ := h
  obtain ⟨y,R,hy,g⟩ := hx.up
  obtain ⟨a,l,r⟩ := g.exists_run p
  let n := v.length + (p - R a).toNat
  refine ⟨zseg y a n,x (R a),⟨y,hy,a,by rw [length_zseg]⟩,?_⟩
  rw [g.E_zseg,← e]
  apply window l
  have := g.add_le a n
  unfold n at *
  omega

def Good (v : Word) := ∀ t ∈ rl v, t ≤ 2

lemma good_prefix {u v : Word} (h : u <+: v) (g : Good v) : Good u := by
  have r : Good v.reverse := by simpa [Good,rl_reverse] using g
  have t := tf_suffix (List.reverse_suffix.mpr h) r
  simpa [rl_reverse,Good] using t

lemma parent {v : Word} (h : Lang v) : Good v ∧ Lang (Dw v) := by
  obtain ⟨u,c,⟨x,hx,p,e⟩,a,b,eq⟩ := cover_run h
  have g : Good (E c u) := by
    intro i hi
    rw [rl_E,List.mem_map] at hi
    obtain ⟨z,_,rfl⟩ := hi
    cases z <;> simp [val]
  have t := Dw_E_infix c u
  rw [← eq] at g t
  have ga := good_prefix (List.prefix_append (a++v) b) g
  have q : Dw (a++v) <+: Dw (a++v++b) := by
    apply List.reverse_suffix.mp
    rw [← Dw_reverse,← Dw_reverse]
    apply Dw_suffix (List.reverse_suffix.mpr (List.prefix_append _ _))
    rw [rl_reverse]
    simpa only [Good,List.mem_reverse] using g
  have i := (Dw_suffix (List.suffix_append a v) ga).isInfix.trans (q.isInfix.trans t)
  exact ⟨tf_suffix (List.suffix_append a v) ga, x,hx,middle e i⟩

theorem smooth_iff {v : Word} : Lang v ↔ Smooth v := by
  refine ⟨fun h j => (parent (v := Dw^[j] v) ?_).1,of_smooth⟩
  induction j with
  | zero => exact h
  | succ j ih => rw [Function.iterate_succ_apply']; exact (parent ih).2

theorem inclusion {v : Word} (h : RO.IsFactor v) : Lang v := by
  obtain ⟨a,e⟩ := h
  exact of_smooth (e ▸ smooth_seg a (a+v.length))

theorem extend_X {v : Word} (h : Lang v) (m : ℕ) :
    ∃ t : Word, t.length = m ∧ Lang (v ++ t) := by
  obtain ⟨x,hx,p,e⟩ := h
  refine ⟨zseg x (p+v.length) m,length_zseg _ _ _,x,hx,p,?_⟩
  rw [List.length_append,length_zseg,zseg_add,e]

theorem extend_K {v : Word} (h : RO.IsFactor v) (m : ℕ) :
    ∃ t : Word, t.length = m ∧ RO.IsFactor (v ++ t) := by
  obtain ⟨a,e⟩ := h
  refine ⟨seg (a+v.length) (a+v.length+m),by rw [length_seg]; omega,a,?_⟩
  rw [List.length_append,length_seg,Nat.add_sub_cancel_left,← Nat.add_assoc]
  exact (seg_append (Nat.le_add_right a v.length) (Nat.le_add_right _ m)).symm.trans
    (congrArg (· ++ seg (a+v.length) (a+v.length+m)) e)

theorem language_eq : {w | RO.IsFactor w} = {w | Lang w} ↔ Universal := by
  constructor
  · intro e v hv
    have t : v ∈ {w | Lang w} := of_smooth hv
    rwa [← e] at t
  · intro h
    ext v
    exact ⟨inclusion,fun t => h _ (smooth_iff.mp t)⟩

theorem published_D : TailRec ↔ {w | RO.IsFactor w} = {w | Lang w} ∨ ExactTwo := by
  rw [language_eq,theoremD]

theorem published_zero (hz : price = 0) :
    TailRec ↔ {w | RO.IsFactor w} = {w | Lang w} := by
  rw [language_eq,zero_test hz]

#print axioms published_zero
#print axioms smooth_iff
#print axioms published_D
end Kol.TailTwo
